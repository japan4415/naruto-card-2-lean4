CREATE TABLE matches (
  room TEXT PRIMARY KEY NOT NULL,
  host TEXT NOT NULL REFERENCES players(id) ON DELETE CASCADE,
  guest TEXT NOT NULL REFERENCES players(id) ON DELETE CASCADE,
  updated INTEGER NOT NULL,
  latest INTEGER NOT NULL,
  result TEXT NOT NULL
);
CREATE INDEX matches_host ON matches(host,updated);
CREATE INDEX matches_guest ON matches(guest,updated);
CREATE INDEX matches_updated ON matches(updated);
CREATE TABLE steps (
  room TEXT NOT NULL REFERENCES matches(room) ON DELETE CASCADE,
  n INTEGER NOT NULL,
  body TEXT NOT NULL,
  PRIMARY KEY(room,n)
);
