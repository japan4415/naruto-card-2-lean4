-- Only the search index. Admission and one-use invitations stay in the room.
CREATE TABLE lobbies (
  room TEXT PRIMARY KEY NOT NULL,
  player TEXT NOT NULL UNIQUE REFERENCES players(id) ON DELETE CASCADE,
  session_digest TEXT NOT NULL REFERENCES sessions(digest) ON DELETE CASCADE,
  mode TEXT NOT NULL CHECK(mode IN ('deal','scene')),
  host_seat INTEGER NOT NULL CHECK(host_seat IN (0,1)),
  starter INTEGER NOT NULL CHECK(starter IN (0,1)),
  created INTEGER NOT NULL,
  live_until INTEGER NOT NULL
);
CREATE INDEX lobbies_live ON lobbies(live_until);
