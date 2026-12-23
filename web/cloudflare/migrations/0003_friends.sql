-- A shareable code is independent of the private WebAuthn user handle.
CREATE TABLE friend_codes (
  player TEXT PRIMARY KEY NOT NULL REFERENCES players(id) ON DELETE CASCADE,
  code TEXT UNIQUE NOT NULL
);
CREATE TABLE friendships (
  sender TEXT NOT NULL REFERENCES players(id) ON DELETE CASCADE,
  recipient TEXT NOT NULL REFERENCES players(id) ON DELETE CASCADE,
  accepted INTEGER NOT NULL DEFAULT 0 CHECK(accepted IN (0,1)),
  CHECK(sender<>recipient),
  PRIMARY KEY(sender,recipient)
);
CREATE UNIQUE INDEX friendships_pair ON friendships(min(sender,recipient),max(sender,recipient));
CREATE INDEX friendships_incoming ON friendships(recipient,sender);
