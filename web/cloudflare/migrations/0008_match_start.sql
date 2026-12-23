-- Earlier matches have no reliable start time. Their last move is not the start.
ALTER TABLE matches ADD COLUMN started INTEGER;
